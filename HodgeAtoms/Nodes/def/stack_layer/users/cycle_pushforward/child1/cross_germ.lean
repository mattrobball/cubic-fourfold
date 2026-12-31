module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The coarse-pair rational germ of a global function on a common affine open `D` is the
same for the two coarse pairs, when the two coarse morphisms are identified by the
isomorphism `e : M₁ ≅ M₂` of coarse spaces (invertibly modified) and the two maps from `D`
to the coarse spaces agree through `e`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.child1.cross_germ"]
theorem coarsePairSectionToRationalGerm_eq_of_common {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (M₁ : AlgSpace.{u}) (π₁ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₁))
    (hc₁ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₁ π₁)
    (V₁ : Scheme.{u}) [IsIntegral V₁] (hV₁ : IsAffine V₁ ∧ Nonempty V₁ ∧ IsIntegral V₁)
    (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (hj₁ : (@IsOpenImmersion).presheaf j₁)
    (hd₁ : DenseRange (Points.map j₁))
    (M₂ : AlgSpace.{u}) (π₂ : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M₂))
    (hc₂ : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M₂ π₂)
    (V₂ : Scheme.{u}) [IsIntegral V₂] (hV₂ : IsAffine V₂ ∧ Nonempty V₂ ∧ IsIntegral V₂)
    (j₂ : yoneda.obj V₂ ⟶ M₂.obj) (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (hd₂ : DenseRange (Points.map j₂))
    (e : M₁ ≅ M₂)
    (hμ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) π₂))
    (D : { D : Scheme.{u} // IsAffine D ∧ Nonempty D })
    (a₁ : D.1 ⟶ V₁) [IsOpenImmersion a₁] (a₂ : D.1 ⟶ V₂) [IsOpenImmersion a₂]
    (hfact : yoneda.map a₂ ≫ j₂ = yoneda.map a₁ ≫ j₁ ≫ e.hom.hom)
    (s : globalFunctions (yoneda.obj D.1)) :
    coarsePairSectionToRationalGerm X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ D a₁
        (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ D a₁)
        (coarsePairPullback_imageContainment X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ D a₁
          (coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁
            D a₁)) s =
      coarsePairSectionToRationalGerm X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ D a₂
        (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ D a₂)
        (coarsePairPullback_imageContainment X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ D a₂
          (coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂
            D a₂)) s := by
  classical
  obtain ⟨μ⟩ := hμ
  have hπ : π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom e.hom.hom) = π₂ :=
    strongTrans_eq_of_pt (fun T x => hom_eq M₂.obj ((μ.app ⟨op T⟩).toNatTrans.app x))
  have hcompat : ∀ {V' : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor}
      (φ : V'.V.obj ⟶ yoneda.obj D.1),
      φ ≫ (yoneda.map a₁ ≫ j₁) =
          homOfStrongTrans (X := V'.V.obj) (Y := M₁.obj) (V'.v.vcomp π₁) →
      φ ≫ (yoneda.map a₂ ≫ j₂) =
          homOfStrongTrans (X := V'.V.obj) (Y := M₂.obj) (V'.v.vcomp π₂) := by
    intro V' φ hφ
    calc φ ≫ (yoneda.map a₂ ≫ j₂)
        = (φ ≫ (yoneda.map a₁ ≫ j₁)) ≫ e.hom.hom := by
          rw [hfact, Category.assoc, Category.assoc]
      _ = homOfStrongTrans (X := V'.V.obj) (Y := M₁.obj) (V'.v.vcomp π₁) ≫ e.hom.hom := by
          rw [hφ]
      _ = homOfStrongTrans (X := V'.V.obj) (Y := M₂.obj)
            (V'.v.vcomp (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom e.hom.hom))) := by
          ext T x
          exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            e.hom.hom _).symm
      _ = homOfStrongTrans (X := V'.V.obj) (Y := M₂.obj) (V'.v.vcomp π₂) := by
          rw [hπ]
  have hOD1 := coarsePairPointPreimage_open_dense X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁
    D a₁
  have hOD2 := coarsePairPointPreimage_open_dense X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂
    D a₂
  have hRange1 := coarsePairPullback_imageContainment X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁
    hd₁ D a₁ hOD1
  have hRange2 := coarsePairPullback_imageContainment X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂
    hd₂ D a₂ hOD2
  obtain ⟨r, hr⟩ : ∃ r, rationalSection.mk r =
      coarsePairSectionToRationalGerm X W M₂ hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ D a₂
        hOD2 hRange2 s := by
    apply rationalSection.inductionOn (motive := fun q => ∃ r, rationalSection.mk r = q)
    intro r
    exact ⟨r, rfl⟩
  obtain ⟨Bd, hBd, hagree⟩ := coarsePairSectionToRationalGerm_agreement_of_mk_eq X W M₂
    hDM hSep hFT π₂ hc₂ V₂ hV₂ j₂ hj₂ hd₂ D a₂ hOD2 hRange2 s r hr
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let Bd' : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s} :=
    ⟨Bd.1 ∩ coarseOpenPointPreimage (M := M₁.obj) π₁ (yoneda.map a₁ ≫ j₁),
      Bd.2.1.inter hOD1.1, Bd.2.2.inter_of_isOpen_left hOD1.2 Bd.2.1⟩
  have hBd' : Bd'.1 ⊆ r.1.1 ∩
      coarseOpenPointPreimage (M := M₁.obj) π₁ (yoneda.map a₁ ≫ j₁) :=
    fun p hp => ⟨(hBd hp.1).1, hp.2⟩
  have hmk : rationalSection.mk r =
      coarsePairSectionToRationalGerm X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁ hd₁ D a₁
        hOD1 hRange1 s :=
    coarsePairSectionToRationalGerm_mk_eq_of_agreement X W M₁ hDM hSep hFT π₁ hc₁ V₁ hV₁ j₁ hj₁
      hd₁ D a₁ hOD1 hRange1 s r Bd' hBd' (fun S φ hφ =>
        hagree (op ⟨S.unop.1, fun T g t => (S.unop.2 T g t).1⟩) φ (hcompat φ hφ))
  exact hmk.symm.trans hr

end HodgeAtoms.Stack
