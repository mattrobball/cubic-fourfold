module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cartesian_atlas
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.def.stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- A map to the classifying stack marked by the trivial torsor over every test point is isomorphic to the standard quotient atlas. -/
theorem quotientUnitAtlasComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (quotientAtlasMap G.X (Over.mk (𝟙 S))) t) := by
  let c : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨P, sP, hsP, -, hc⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G P c ⟨eqToIso hc⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨sP.left⟩⟩
  have h₁ : sP.left ≫ P.π.left = 𝟙 S := congrArg CommaMorphism.left hsP
  have h₂ : sP.left ≫ P.E.hom = 𝟙 S := (Over.w sP).trans (Category.id_comp _)
  have key : ∀ (a b : S ⟶ S), a = 𝟙 S → b = 𝟙 S →
      ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨b⟩⟩) →
      Nonempty ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := key _ _ h₁ h₂ m
  let i₂ := (StackInGroupoids.yonedaEquiv S
    (quotientStackOver G.X (Over.mk (𝟙 S))).X).functor.preimageIso j
  exact ⟨i₂⟩

/-- For an action of a smooth affine group on a slice stack represented by a scheme P, the scheme P is the base change of the standard atlas of the classifying stack by the quotient forgetful map. -/
theorem quotientSchemeFrameSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P : Over S) (hP : X.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)) :
    ∃ (p : StackInGroupoids.Hom (schemeStack P.left) (stackActionQuotient G X A).X)
      (q : StackInGroupoids.Hom (schemeStack P.left) (schemeStack S)),
      IsTwoCartesian (A := schemeStack P.left) (B := schemeStack S)
        (C := (stackActionQuotient G X A).X)
        (D := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
        q p (quotientAtlasMap G.X (Over.mk (𝟙 S))) (stackActionQuotientForget G X A).left := by
  obtain ⟨k,t,h,ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
  obtain ⟨e⟩ := quotientUnitAtlasComparison G t ht
  obtain ⟨f,hf⟩ := ofSlice_ofPresheaf_equiv_schemeStack P X.property.1 X.property.2 hP
  exact ⟨_, _, isTwoCartesian_swap (isTwoCartesian_vcomp_fiberwiseEquiv hf
    (isTwoCartesian_of_iso_bottom e.symm h))⟩

end HodgeAtoms
