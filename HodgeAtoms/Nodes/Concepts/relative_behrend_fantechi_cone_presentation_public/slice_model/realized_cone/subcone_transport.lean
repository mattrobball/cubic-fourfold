module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack.ideal_eq_comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_first_projection
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.intro.api

/-!
# Transport of a graded closed subcone along an equivalence of total stacks

The inverse image of a graded closed subcone under a graded equivalence of total stacks over
an equivalence of bases is again a graded closed subcone, once it has a homogeneous cone
presentation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Membership in a closed substack does not change along an isomorphism. -/
private theorem ClosedSubstack.prop_of_iso {E : StackInGroupoids.{u}} (D : ClosedSubstack E)
    {T : LocallyDiscrete Scheme.{u}ᵒᵖ} {x y : E.toSchPseudofunctor.obj T} (i : x ≅ y)
    (hx : D.objects.prop T x) : D.objects.prop T y := by
  haveI := D.isClosedUnderIsomorphisms
  haveI := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
    (P := D.objects) T
  exact (D.objects.prop T).prop_of_iso i hx

section

variable {S : Scheme.{u}} {X M W E : StackInGroupoids.{u}}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pM : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (g : StackInGroupoids.Hom X M) (overBase : g ≫ pM ≅ pX)
    (πE : StackInGroupoids.Hom E M) (A : Cones.PointedContractingA1Action M E πE pM)
    (pW : StackInGroupoids.Hom W X) (B : Cones.PointedContractingA1Action X W pW pX)
    (graded : @Cones.EquivariantMorphism S X W (twoFibreProductStack πE g) pW
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πE g) pX B (A.pullback g pX overBase))
    (w : StackInGroupoids.Hom W E)
    (hfst : graded.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πE g ≅ w)

include overBase graded hfst in
/-- Under an equivariant morphism to a base-changed action, the zero section goes to the zero
section. -/
private theorem nonempty_zeroSection_iso (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((A.zeroSection.app ⟨op T⟩).toFunctor.obj ((g.app ⟨op T⟩).toFunctor.obj x) ≅
      (w.app ⟨op T⟩).toFunctor.obj ((B.zeroSection.app ⟨op T⟩).toFunctor.obj x)) := by
  obtain ⟨⟨eZero, -⟩, -⟩ := A.existsPullbackFirstProjections g pX overBase
  have i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eZero ⟨op T⟩)).app x
  have i₂ := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πE g).app ⟨op T⟩).toFunctor.mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp graded.zeroMod ⟨op T⟩)).app x)
  have i₃ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hfst ⟨op T⟩)).app
    ((B.zeroSection.app ⟨op T⟩).toFunctor.obj x)
  exact ⟨i₁.symm ≪≫ i₂.symm ≪≫ i₃⟩

include overBase graded hfst in
/-- Under an equivariant morphism to a base-changed action, scalars act compatibly. -/
private theorem nonempty_action_iso (T : Scheme.{u}) (s : T.presheaf.obj (op ⊤))
    (z : W.toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((A.m T s).obj ((w.app ⟨op T⟩).toFunctor.obj z) ≅
      (w.app ⟨op T⟩).toFunctor.obj ((B.m T s).obj z)) := by
  obtain ⟨⟨-, mProj⟩, -⟩ := A.existsPullbackFirstProjections g pX overBase
  have i₁ := (A.m T s).mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hfst ⟨op T⟩)).app z)
  have i₂ := (mProj T s).app ((graded.φ.app ⟨op T⟩).toFunctor.obj z)
  have i₃ := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πE g).app ⟨op T⟩).toFunctor.mapIso
    ((graded.actMod T s).app z)
  have i₄ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hfst ⟨op T⟩)).app
    ((B.m T s).obj z)
  exact ⟨i₁.symm ≪≫ i₂.symm ≪≫ i₃.symm ≪≫ i₄⟩

end

/-- Let `image` be a graded closed subcone of `E` over `M`, and `w : W ⟶ E` an equivalence of
stacks which lifts to an equivariant morphism from an action on `W` over `X` to the base change
of the action on `E` along `g : X ⟶ M`. If the inverse image of the subcone has a homogeneous
cone presentation, then it is a graded closed subcone of `W` over `X`, with the given projection
and action, and every chart condition for the composite `q ≫ w` gives the graded chart
identification. -/
theorem exists_subcone_transport {S : Scheme.{u}} {X M : StackOver S}
    {W Ecal Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X.X)
    (g : StackInGroupoids.Hom X.X M.X)
    (overBase : (g ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (pW : StackInGroupoids.Hom W X.X)
    (B : Cones.PointedContractingA1Action X.X W pW X.toBase)
    (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
    (graded : @Cones.EquivariantMorphism S X.X W (twoFibreProductStack image.p g) pW
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} image.p g) X.toBase B
      (image.contractionAction.pullback g X.toBase overBase))
    (hfst : Nonempty
      (graded.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} image.p g ≅ w.hom))
    (hpres : HasHomogeneousConePresentation pW B
      (ClosedSubstack.inverseImage (X := W) (Y := Ecal) image.subcone w.hom))
    (π : StackInGroupoids.Hom Z X.X) (q : StackInGroupoids.Hom Z W)
    (chart : (t : StackInGroupoids.Hom Z Ecal) →
      (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor)) (t.vcomp image.p) (π.vcomp g)) → Prop)
    (hchart : ∃ hOver, chart (q.vcomp w.hom) hOver) :
    ∃ C : PresentationCompatibleClosedSubconeStack X W, C.p = pW ∧
      HasGradedConeChartIdentification g overBase C image π q chart := by
  obtain ⟨hfst⟩ := hfst
  refine ⟨{ isDeligneMumford := hX
            p := pW
            contractionAction := B
            subcone := ClosedSubstack.inverseImage (X := W) (Y := Ecal) image.subcone w.hom
            contains_zero := ?_
            contraction_invariant := ?_
            homogeneous_ideal_pullback := hpres.homogeneous_ideal_pullback
            presentation_compatible := ?_ }, rfl, ?_⟩
  · intro T x
    rw [ClosedSubstack.mem_inverseImage_iff]
    obtain ⟨i⟩ := nonempty_zeroSection_iso g overBase image.p image.contractionAction pW B
      graded w.hom hfst T.as.unop x
    exact ClosedSubstack.prop_of_iso _ i (image.contains_zero _ _)
  · intro T c z hz
    rw [ClosedSubstack.mem_inverseImage_iff] at hz ⊢
    obtain ⟨i⟩ := nonempty_action_iso g overBase image.p image.contractionAction pW B
      graded w.hom hfst T.as.unop c z
    exact ClosedSubstack.prop_of_iso _ i (image.contraction_invariant _ _ _ hz)
  · intro U u pres₁ pres₂ f _ hπ _ J₁ J₂ h₁ h₂
    obtain ⟨i⟩ := hπ
    exact ClosedSubstack.ideal_eq_comap _ pres₁.π pres₂.π f i J₁ J₂ h₁ h₂
  · exact hasGradedConeChartIdentification_of_data g overBase _ image π q chart w graded rfl
      ⟨hfst⟩ hchart

end HodgeAtoms.Stack
