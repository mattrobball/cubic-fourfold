module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- A map of schemes that is a fibrewise equivalence on the associated stacks is an
isomorphism. -/
theorem isIso_of_schemeStackMap_isFiberwiseEquiv {U V : Scheme.{0}} (f : U ⟶ V)
    (hf : (schemeStackMap f).IsFiberwiseEquiv) : IsIso f := by
  have h := (StackInGroupoids.Hom.isFiberwiseEquiv_iff (schemeStackMap f)).mp hf
  have hobj : ∀ {W : Scheme.{0}} (g : W ⟶ U),
      ((schemeStackMap f).app ⟨op W⟩).toFunctor.obj ⟨⟨g⟩⟩ =
        (show ULift.{1} (Discrete (W ⟶ V)) from ⟨⟨g ≫ f⟩⟩) := fun g => by
    rw [schemeStackMap_def]
    rfl
  have hdisc : ∀ {W : Scheme.{0}} {a b : (schemeStack V).toSchPseudofunctor.obj ⟨op W⟩},
      (a ⟶ b) → a.down.as = b.down.as := fun m => Discrete.eq_of_hom m
  have := h V
  have := h U
  let F := ((schemeStackMap f).app ⟨op V⟩).toFunctor
  let y : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨𝟙 V⟩⟩
  let g : V ⟶ U := (F.objPreimage y).down.as
  have hg : g ≫ f = 𝟙 V := by
    have h1 := hdisc (F.objObjPreimageIso y).hom
    have h2 : F.obj (F.objPreimage y) = ⟨⟨g ≫ f⟩⟩ := hobj g
    rw [h2] at h1
    exact h1
  let F' := ((schemeStackMap f).app ⟨op U⟩).toFunctor
  let x₁ : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨f ≫ g⟩⟩
  let x₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
  have hx : F'.obj x₁ = F'.obj x₂ := by
    refine (hobj (f ≫ g)).trans (Eq.trans ?_ (hobj (𝟙 U)).symm)
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp]
  have hfg : f ≫ g = 𝟙 U := Discrete.eq_of_hom (F'.preimage (eqToHom hx))
  exact ⟨g, hfg, hg⟩

variable {S : Scheme.{0}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]

/-- A point of the classifying stack that classifies trivial torsors pulls the classifying map
of a torsor back to its total space. -/
theorem torsor_total_isTwoCartesian_of_trivial
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{0}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hc : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P))) :
    IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t c := by
  let a : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨N, s, hs, _, ha⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G N a ⟨eqToIso ha⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨s.left⟩⟩
  have h₁ : s.left ≫ N.π.left = 𝟙 S := congrArg CommaMorphism.left hs
  have h₂ : s.left ≫ N.E.hom = 𝟙 S := (Over.w s).trans (Category.id_comp _)
  have compare : ∀ (x y : S ⟶ S), x = 𝟙 S → y = 𝟙 S →
      ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) →
      Nonempty ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := compare _ _ h₁ h₂ m
  exact torsor_total_isTwoCartesian G.X P c hc N s hs t ⟨j.symm ≪≫ eqToIso ha⟩

/-- For a torsor `P` over a scheme `B`, identify `B` with the quotient of the total space.
Then the atlas of the quotient becomes the projection of the torsor, up to an automorphism of
the total space. -/
theorem exists_torsor_atlas_comparison {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hA : A.action = (schemeActionPoints G P.E ⋙ discreteCat.{0, 1}).toPseudofunctor')
    (c : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
      (quotientStackOver G.X (Over.mk (𝟙 S))))
    (hc : Nonempty ((c.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P)))
    (u : StackInGroupoids.Hom (schemeStack P.E.left)
      (StackOver.ofSlice X.val X.property.1 X.property.2).X) (hu : u.IsFiberwiseEquiv) :
    ∃ (e : StackInGroupoids.Hom (schemeStack B.left) (stackActionQuotient G X A).X)
      (e' : StackInGroupoids.Hom (stackActionQuotient G X A).X (schemeStack B.left))
      (σ : P.E.left ≅ P.E.left),
      Nonempty (@Iso ((schemeStack B.left).toSchPseudofunctor ⟶ _)
        Pseudofunctor.StrongTrans.homCategory
        (e.vcomp (stackActionQuotientForget G X A).left) c.left) ∧
      Nonempty (@Iso ((schemeStack B.left).toSchPseudofunctor ⟶
        (schemeStack B.left).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (e.vcomp e') (𝟙 _)) ∧
      Nonempty (@Iso ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (stackActionQuotient G X A).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (e'.vcomp e) (𝟙 _)) ∧
      Nonempty (@Iso ((schemeStack P.E.left).toSchPseudofunctor ⟶
        (schemeStack B.left).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (u.vcomp ((stackActionQuotientAtlasMap G X A).left.vcomp e'))
        (schemeStackMap (σ.hom ≫ P.π.left))) := by
  obtain ⟨e, he, ⟨i⟩⟩ := quotientStack_openTorsor_equiv G B P X A hA c hc
  obtain ⟨e', he', ⟨j⟩, ⟨j'⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  obtain ⟨t, sq, ht⟩ := stackActionQuotientAtlasMap_cartesian G X A
  have sqP := torsor_total_isTwoCartesian_of_trivial G t ht P c.left hc
  let e₀ : StackInGroupoids.Hom (schemeStack B.left) (stackActionQuotient G X A).X := e.left
  let e₁ : StackInGroupoids.Hom (stackActionQuotient G X A).X (schemeStack B.left) := e'.left
  let q := (stackActionQuotientForget G X A).left
  have cell : @Iso ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e₁.vcomp c.left) q :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e₁ i.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) e₁ e₀ q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) j q ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q
  obtain ⟨w, hw, -⟩ := exists_isTwoCartesian_of_paste sqP cell (isTwoCartesian_swap sq)
  have hwe := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hw he'
  obtain ⟨z⟩ := hw.twoCell
  obtain ⟨σ, ⟨iσ⟩⟩ := exists_schemeStackMap_iso (u.vcomp w)
  have huw : StackInGroupoids.Hom.IsFiberwiseEquiv (X := schemeStack P.E.left)
      (Y := schemeStack P.E.left) (u.vcomp w) := hu.comp hwe
  have hσ : IsIso σ := isIso_of_schemeStackMap_isFiberwiseEquiv σ (isFiberwiseEquiv_of_iso iσ.symm huw)
  refine ⟨e₀, e₁, asIso σ, ⟨i⟩, ⟨j'⟩, ⟨j⟩, ⟨?_⟩⟩
  exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u z.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) u w (schemeStackMap P.π.left)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) iσ (schemeStackMap P.π.left) ≪≫
    schemeStackMapCompIso σ P.π.left _ rfl

end HodgeAtoms.Stack
