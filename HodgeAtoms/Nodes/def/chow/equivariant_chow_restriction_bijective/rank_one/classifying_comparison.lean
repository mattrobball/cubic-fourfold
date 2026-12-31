module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.scheme_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_atlas
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.change.atlas.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- Chase the atlas of a quotient through a map of quotients: with all squares commuting up to
isomorphism, the map induced on the base is covered by the map of the atlases. -/
theorem nonempty_iso_atlas_chase {𝓑 : Type*} [Bicategory 𝓑] {U V X Y E F B C : 𝓑}
    (p : U ⟶ X) (a : X ⟶ E) (e' : E ⟶ B) (e : B ⟶ E) (n : E ⟶ F) (k : F ⟶ C) (v : X ⟶ Y)
    (a' : Y ⟶ F) (i : U ⟶ V) (q : V ⟶ Y) (s : U ⟶ B) (t : V ⟶ C) (K : B ⟶ C)
    (h₁ : p ≫ a ≫ e' ≅ s) (h₂ : e' ≫ e ≅ 𝟙 E) (h₃ : a ≫ n ≅ v ≫ a') (h₄ : p ≫ v ≅ i ≫ q)
    (h₅ : q ≫ a' ≫ k ≅ t) (h₆ : (e ≫ n) ≫ k ≅ K) : Nonempty (s ≫ K ≅ i ≫ t) :=
  ⟨Bicategory.whiskerRightIso h₁.symm K ≪≫ Bicategory.whiskerLeftIso (p ≫ a ≫ e') h₆.symm ≪⊗≫
    Bicategory.whiskerLeftIso p (Bicategory.whiskerLeftIso a
      (Bicategory.whiskerRightIso h₂ (n ≫ k))) ≪⊗≫
    Bicategory.whiskerLeftIso p (Bicategory.whiskerRightIso h₃ k) ≪⊗≫
    Bicategory.whiskerRightIso h₄ (a' ≫ k) ≪⊗≫ Bicategory.whiskerLeftIso i h₅⟩

/-- The classifying maps of two quotients correspond under a map of quotients followed by a
change of group. -/
theorem nonempty_iso_classifying_chase {𝓑 : Type*} [Bicategory 𝓑] {B C E E' F G : 𝓑}
    (e : B ⟶ E) (n : E ⟶ E') (h : E' ⟶ F) (k : F ⟶ C) (k' : C ⟶ F) (b₁ : E ⟶ G) (b₂ : E' ⟶ G)
    (b₃ : F ⟶ G) (m : G ⟶ G) (cP : B ⟶ G) (cQ : C ⟶ G) (K : B ⟶ C)
    (h₁ : e ≫ b₁ ≅ cP) (h₂ : n ≫ b₂ ≅ b₁) (h₃ : h ≫ b₃ ≅ b₂ ≫ m) (h₄ : k ≫ k' ≅ 𝟙 F)
    (h₅ : k' ≫ b₃ ≅ cQ) (h₆ : (e ≫ n ≫ h) ≫ k ≅ K) : Nonempty (cP ≫ m ≅ K ≫ cQ) :=
  ⟨Bicategory.whiskerRightIso h₁.symm m ≪⊗≫
    Bicategory.whiskerLeftIso e (Bicategory.whiskerRightIso h₂.symm m) ≪⊗≫
    Bicategory.whiskerLeftIso e (Bicategory.whiskerLeftIso n h₃.symm) ≪⊗≫
    Bicategory.whiskerLeftIso (e ≫ n ≫ h) (Bicategory.whiskerRightIso h₄.symm b₃) ≪⊗≫
    Bicategory.whiskerRightIso h₆ (k' ≫ b₃) ≪≫ Bicategory.whiskerLeftIso K h₅⟩

/-- A map of schemes over `S` between whose classifying maps to a stack over `S` there is an
isomorphism is a map over `S`. -/
theorem over_of_classifying_iso {S : Scheme.{0}} {B C : Over S} {G : StackOver S}
    (c : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))) G)
    (d : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map C.hom))) G)
    (g : B.left ⟶ C.left)
    (h : Nonempty (@Iso ((schemeStack B.left).toSchPseudofunctor ⟶ G.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory c.left ((schemeStackMap g).vcomp d.left))) :
    g ≫ C.hom = B.hom := by
  obtain ⟨i⟩ := h
  let x : (schemeStack B.left).toSchPseudofunctor.obj ⟨op B.left⟩ := ⟨⟨𝟙 B.left⟩⟩
  have h1 := StackOver.Hom.str_app c _ x
  have h2 := StackOver.Hom.str_app d _ (((schemeStackMap g).app ⟨op B.left⟩).toFunctor.obj x)
  have h3 : G.str ((c.left.app ⟨op B.left⟩).toFunctor.obj x) =
      G.str ((d.left.app ⟨op B.left⟩).toFunctor.obj
        (((schemeStackMap g).app ⟨op B.left⟩).toFunctor.obj x)) :=
    hom_eq (yoneda.obj S) ((G.toBase.app ⟨op B.left⟩).toFunctor.map
      ((i.hom.as.app ⟨op B.left⟩).toNatTrans.app x))
  have h4 : 𝟙 B.left ≫ B.hom = (𝟙 B.left ≫ g) ≫ C.hom :=
    ((StackOver.ofAlgSpace_str _ _).symm.trans (h1.symm.trans (h3.trans h2))).trans
      (StackOver.ofAlgSpace_str _ _)
  rw [Category.id_comp, Category.id_comp] at h4
  exact h4.symm

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
local notation "Sch(" X ")" => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom X)))

/-- Let `P ⟶ B` and `Q ⟶ C` be torsors under the one-dimensional torus and let `i : P ⟶ Q` be a
map that is equivariant along an endomorphism `ρ` of the torus. Then the classifying map of `P`
followed by the endomorphism of the classifying stack given by `ρ` is the classifying map of `Q`
preceded by a map `g : B ⟶ C`, and `g` is covered by `i` up to automorphisms of `P` and `Q`. -/
theorem exists_classifying_comparison (ρ : T ⟶ T) (m : StackOver.Hom BT BT)
    (hm : ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack
        (stackActionQuotientSliceStack T X.stack X.action) X.action c (𝟙 _) →
      IsTwoCartesian (stackActionQuotientChangeGroupMap T ρ X.stack X.action c).left
        (stackActionQuotientForget T X.stack (X.action.restrictGroup (yonedaGrp.map ρ))).left
        (stackActionQuotientForget T X.stack X.action).left m.left)
    {B C : Over S} (P : QuotientStackObj (T).X (Over.mk (𝟙 S)) B)
    (Q : QuotientStackObj (T).X (Over.mk (𝟙 S)) C)
    [IsSeparated Q.E.hom] [LocallyOfFiniteType Q.E.hom] [QuasiCompact Q.E.hom]
    (i : P.E ⟶ Q.E) (hi : γ[(T).X, P.E] ≫ i = (ρ.hom.hom ⊗ₘ i) ≫ γ[(T).X, Q.E])
    (cP : StackOver.Hom Sch(B) BT) (cQ : StackOver.Hom Sch(C) BT)
    (hP : Nonempty ((cP.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (BT).X.toSchPseudofunctor.obj ⟨op B.left⟩ from SliceExtension.mk B.hom P)))
    (hQ : Nonempty ((cQ.left.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
      (show (BT).X.toSchPseudofunctor.obj ⟨op C.left⟩ from SliceExtension.mk C.hom Q))) :
    ∃ (g : B ⟶ C) (i' : P.E ⟶ Q.E) (σ : P.E.left ≅ P.E.left) (τ : Q.E.left ≅ Q.E.left),
      i'.left = σ.hom ≫ i.left ≫ τ.hom ∧ i' ≫ Q.π = P.π ≫ g ∧
      Nonempty (@Iso ((schemeStack B.left).toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (cP.left.vcomp m.left) ((schemeStackMap g.left).vcomp cQ.left)) := by
  have hsm : Smooth (T).X.hom := splitTorus_smooth 1
  obtain ⟨X, A, hX, hA, -⟩ := stackActionQuotient_ofScheme T P.E
  obtain ⟨Y, D, hY, hD, -⟩ := stackActionQuotient_ofScheme T Q.E
  let Y' : AffineEquivariantDMStack ℂ 1 := ⟨Y, D, representedSliceDMFiniteType Q.E Y hY⟩
  obtain ⟨d, hd⟩ := exists_identityEvaluationCocone_concrete T Y D
  let R := D.restrictGroup (yonedaGrp.map ρ)
  have hR := restrictGroup_schemeActionPoints ρ Q.E D hD
  obtain ⟨f, p, q, hp, hq, ⟨sq⟩⟩ := @exists_schemeAction_map _ T _ _ _ P.E Q.E P.act
    (Mod.scalarRestriction ρ.hom.hom Q.E) i
    (by
      let _ : ModObj (T).X Q.E := Mod.scalarRestriction ρ.hom.hom Q.E
      refine ⟨hi.trans ?_⟩
      rw [Mod.scalarRestriction_smul, tensorHom_def', Category.assoc]
      rfl) X Y A R hX hY hA hR
  obtain ⟨e, e', σ, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩, ⟨i₄⟩⟩ := exists_torsor_atlas_comparison T P X A hA cP hP p hp
  obtain ⟨k, k', τ, ⟨j₁⟩, ⟨j₂⟩, ⟨j₃⟩, ⟨j₄⟩⟩ := exists_torsor_atlas_comparison T Q Y D hD cQ hQ q hq
  let a := (stackActionQuotientAtlasMap T X A).left
  let a' := (stackActionQuotientAtlasMap T Y D).left
  let n := (stackActionQuotientMap T X Y A R f).left
  let h := (stackActionQuotientChangeGroupMap T ρ Y D d).left
  let v := (coherentActionUnderlyingMap T X A Y R f).left
  let b₁ := (stackActionQuotientForget T X A).left
  let b₂ := (stackActionQuotientForget T Y R).left
  let b₃ := (stackActionQuotientForget T Y D).left
  obtain ⟨w₁⟩ := changeGroupMap_atlas_naturality ρ X Y A D f d hd
  obtain ⟨w₂⟩ := (hm Y' d hd).twoCell
  obtain ⟨w₃⟩ := stackActionQuotientMap_forget_iso T X Y A R f
  let N : StackInGroupoids.Hom (stackActionQuotient T X A).X (stackActionQuotient T Y D).X :=
    n.vcomp h
  let K : StackInGroupoids.Hom (schemeStack B.left) (schemeStack C.left) := (e.vcomp N).vcomp k'
  obtain ⟨g₀, ⟨w₄⟩⟩ := exists_schemeStackMap_iso K
  obtain ⟨z₁⟩ := nonempty_iso_atlas_chase (𝓑 := SchPseudofunctor.{0}) p a e' e N k' v a'
    (schemeStackMap i.left) q _ _ (schemeStackMap g₀) i₄ i₃ w₁ sq j₄ w₄
  obtain ⟨z₂⟩ := nonempty_iso_classifying_chase (𝓑 := SchPseudofunctor.{0}) e n h k' k b₁ b₂ b₃
    m.left cP.left cQ.left (schemeStackMap g₀) i₁ w₃ w₂ j₃ j₁ w₄
  have hg₀ : g₀ ≫ C.hom = B.hom := over_of_classifying_iso
    (Over.homMk (cP.left ≫ m.left) (by rw [Category.assoc, Over.w m, Over.w cP])) cQ g₀ ⟨z₂⟩
  let g : B ⟶ C := Over.homMk g₀ hg₀
  have hsq : (σ.hom ≫ P.π.left) ≫ g₀ = i.left ≫ τ.hom ≫ Q.π.left :=
    eq_of_schemeStackMap_iso ((schemeStackMapCompIso _ _ _ rfl).symm ≪≫ z₁ ≪≫
      schemeStackMapCompIso _ _ _ rfl)
  have hcov : (σ.inv ≫ i.left ≫ τ.hom) ≫ Q.π.left = P.π.left ≫ g₀ := by
    rw [Category.assoc, Category.assoc, Iso.inv_comp_eq]
    exact hsq.symm.trans (Category.assoc _ _ _)
  let i' : P.E ⟶ Q.E := Over.homMk (σ.inv ≫ i.left ≫ τ.hom) (by
    rw [← Over.w Q.π, ← Category.assoc, hcov, Category.assoc, hg₀, Over.w])
  exact ⟨g, i', σ.symm, τ, rfl, Over.OverMorphism.ext hcov, ⟨z₂⟩⟩

end HodgeAtoms.Stack
